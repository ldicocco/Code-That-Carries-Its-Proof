import Book.Ch01.Split

/-!
# Chapter 19 · Testing a contract with wrong programs

The contract is `Fair` of Chapter 1. Every clause is tried on programs that should not
pass.
-/

namespace Ch19

open Ch01 (split naive Fair)

-- ANCHOR: clauses
/-- A clause of the contract, as a test that can be run. -/
structure Clause where
  name : String
  holds : (total guests : Nat) → List Nat → Bool

def clauses : List Clause := [
  ⟨"count", fun _ guests shares => shares.length == guests⟩,
  ⟨"exact", fun total _ shares => shares.sum == total⟩,
  ⟨"close", fun _ _ shares => shares.all fun a => shares.all fun b => a ≤ b + 1⟩]
-- ANCHOR_END: clauses

-- ANCHOR: mutants
structure Mutant where
  name : String
  run : (total guests : Nat) → List Nat

def mutants : List Mutant := [
  ⟨"the original", split⟩,
  ⟨"forgets the remainder", naive⟩,
  ⟨"a cent more for all", fun total guests => List.replicate guests (total / guests + 1)⟩,
  ⟨"counts the waiter", fun total guests => split total (guests + 1)⟩,
  ⟨"the first pays the rest", fun total guests =>
    (total / guests + total % guests) :: List.replicate (guests - 1) (total / guests)⟩,
  ⟨"nobody pays", fun _ _ => []⟩,
  ⟨"nobody pays anything", fun _ guests => List.replicate guests 0⟩,
  ⟨"the last pay more", fun total guests => (split total guests).reverse⟩]
-- ANCHOR_END: mutants

-- ANCHOR: table
/-- The clauses that refuse a mutant for some small bill. -/
def refusedBy (mutant : Mutant) : List String :=
  clauses.filterMap fun clause =>
    let passes := (List.range 41).all fun total => (List.range 6).all fun others =>
      clause.holds total (others + 1) (mutant.run total (others + 1))
    if passes then none else some clause.name

/--
info: the original: []
forgets the remainder: [exact]
a cent more for all: [exact]
counts the waiter: [count]
the first pays the rest: [close]
nobody pays: [count, exact]
nobody pays anything: [exact]
the last pay more: []
-/
#guard_msgs in
#eval for mutant in mutants do IO.println s!"{mutant.name}: {refusedBy mutant}"
-- ANCHOR_END: table

theorem sum_ge {m : Nat} : ∀ {shares : List Nat}, (∀ a ∈ shares, m ≤ a) →
    shares.length * m ≤ shares.sum
  | [], _ => by simp
  | a :: rest, all => by
    have := sum_ge (shares := rest) fun b hb => all b (by simp [hb])
    have := all a (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem sum_le {m : Nat} : ∀ {shares : List Nat}, (∀ a ∈ shares, a ≤ m) →
    shares.sum ≤ shares.length * m
  | [], _ => by simp
  | a :: rest, all => by
    have := sum_le (shares := rest) fun b hb => all b (by simp [hb])
    have := all a (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem sum_lt {m a : Nat} (small : a < m) : ∀ {shares : List Nat}, a ∈ shares →
    (∀ b ∈ shares, b ≤ m) → shares.sum < shares.length * m
  | b :: rest, here, all => by
    have head := all b (by simp)
    have tail : ∀ c ∈ rest, c ≤ m := fun c hc => all c (by simp [hc])
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    rcases List.mem_cons.mp here with rfl | here
    · have := sum_le tail
      omega
    · have := sum_lt small here tail
      omega

theorem sum_two {q : Nat} : ∀ {shares : List Nat}, (∀ a ∈ shares, a = q ∨ a = q + 1) →
    shares.sum = shares.length * q + shares.count (q + 1)
      ∧ shares.length = shares.count q + shares.count (q + 1)
  | [], _ => by simp
  | a :: rest, all => by
    have ih := sum_two (shares := rest) fun b hb => all b (by simp [hb])
    have := all a (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul, List.count_cons]
    rcases this with rfl | rfl <;> simp <;> omega

theorem only_two (total guests : Nat) (shares : List Nat) (some_guest : 0 < guests)
    (fair : Fair total guests shares) :
    ∀ a ∈ shares, a = total / guests ∨ a = total / guests + 1 := by
  intro a ha
  have low := sum_ge (m := a - 1) fun b hb => by have := fair.close a ha b hb; omega
  have high := sum_lt (Nat.lt_succ_self a) ha fun b hb => fair.close b hb a ha
  rw [fair.count, fair.exact] at low high
  have := (Nat.le_div_iff_mul_le some_guest).mpr (Nat.mul_comm .. ▸ low)
  have := (Nat.div_lt_iff_lt_mul some_guest).mpr (Nat.mul_comm .. ▸ high)
  omega

-- ANCHOR: unique
/-- `Fair` leaves open who pays the extra cent, and nothing else. -/
theorem fair_leaves_no_choice (total guests : Nat) (shares : List Nat)
    (some_guest : 0 < guests) (fair : Fair total guests shares) :
    shares.Perm (split total guests) := by
-- ANCHOR_END: unique
  have two := only_two total guests shares some_guest fair
  have back := Nat.div_add_mod total guests
  have extra_lt := Nat.mod_lt total some_guest
  obtain ⟨sum_eq, length_eq⟩ := sum_two two
  rw [fair.count] at sum_eq length_eq
  rw [fair.exact] at sum_eq
  rw [List.perm_iff_count]
  intro a
  simp only [split, List.count_append, List.count_replicate]
  have extra : shares.count (total / guests + 1) = total % guests := by omega
  by_cases more : total / guests + 1 = a
  · subst more; simp [extra]
  by_cases less : total / guests = a
  · subst less; simp; omega
  · have : a ∉ shares := fun here => by have := two a here; omega
    simp [more, less, List.count_eq_zero.mpr this]

end Ch19
