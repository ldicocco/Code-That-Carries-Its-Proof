/-!
# Chapter 4 · AnTT for Lean readers

The Lean side of `code/antt/src/Ch04.antt`.
-/

namespace Ch04

-- ANCHOR: sum
def sum : List Nat → Nat
  | [] => 0
  | x :: rest => x + sum rest
-- ANCHOR_END: sum

-- ANCHOR: sum_append
theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [List.cons_append, sum, ih]; omega
-- ANCHOR_END: sum_append

-- ANCHOR: chain
theorem swap_ends (a b c : Nat) (h : a + b = c) : c + b = a + (b + b) :=
  calc c + b = a + b + b := by rw [h]
    _ = a + (b + b) := by omega
-- ANCHOR_END: chain

-- ANCHOR: instance
structure Line where
  price : Nat
  quantity : Nat

class Priced (A : Type) where
  cents : A → Nat

instance : Priced Line where
  cents line := line.price * line.quantity

def cost {A : Type} [Priced A] : List A → Nat
  | [] => 0
  | x :: rest => Priced.cents x + cost rest
-- ANCHOR_END: instance

-- ANCHOR: open
def twice (n : Nat) : Nat := n + n

theorem twice_is (n : Nat) : twice n = n + n := rfl
-- ANCHOR_END: open

end Ch04
