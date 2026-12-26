/-!
# Chapter 6 · Equality and computation

What the checker sees by computing, and what it wants to be told.
-/

namespace Ch06

-- ANCHOR: table
example : 2 + 3 = 5 := rfl
example (n : Nat) : n + 0 = n := rfl
example (n m : Nat) : n + (m + 1) = (n + m) + 1 := rfl
example (n : Nat) : 0 + n = n := by fail_if_success rfl
                                    exact Nat.zero_add n
example (n m : Nat) : n + m = m + n := by fail_if_success rfl
                                          exact Nat.add_comm n m
example (xs : List Nat) : [] ++ xs = xs := rfl
example (xs : List Nat) : xs ++ [] = xs := by fail_if_success rfl
                                              exact List.append_nil xs
example (f : Nat → Nat) : (fun x => f x) = f := rfl
example (p : Nat × Nat) : (p.1, p.2) = p := rfl
-- ANCHOR_END: table

-- ANCHOR: transport
theorem move {α : Type} (P : α → Prop) {a b : α} (same : a = b) (h : P a) : P b :=
  same ▸ h

example (total paid : Nat) (same : total = paid) (h : 0 < total) : 0 < paid := by
  rw [← same]; exact h
-- ANCHOR_END: transport

-- ANCHOR: leibniz
theorem leibniz {α : Type} {a b : α} (alike : ∀ P : α → Prop, P a → P b) : a = b :=
  alike (fun x => a = x) rfl
-- ANCHOR_END: leibniz

-- ANCHOR: eq
inductive Same {α : Type} (a : α) : α → Prop where
  | refl : Same a a

theorem Same.symm {α : Type} {a b : α} : Same a b → Same b a
  | .refl => .refl
-- ANCHOR_END: eq

-- ANCHOR: funext
theorem doubles : (fun n : Nat => n + n) = (fun n => 2 * n) := by
  funext n; omega

/-- info: 'funext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms funext
-- ANCHOR_END: funext

end Ch06
