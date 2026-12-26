/-!
# Appendix D · Tactics side by side

The Lean side of `code/antt/src/AppD.antt`.
-/

namespace AppD

-- ANCHOR: refl
example : 2 + 3 = 5 := rfl
-- ANCHOR_END: refl

-- ANCHOR: assumption
example {A B : Prop} (h : A ∧ B) : B := by
  cases h; assumption
-- ANCHOR_END: assumption

-- ANCHOR: rw
example (P : Nat → Prop) (a b : Nat) (e : a = b) (h : P b) : P a := by
  rw [e]; exact h

example (P : Nat → Prop) (a b : Nat) (e : a = b) (h : P a) : P b := by
  rw [e] at h; exact h
-- ANCHOR_END: rw

-- ANCHOR: simp
example (f : Nat → Nat) (n : Nat) : f (0 + (0 + n)) = f n := by
  simp only [Nat.zero_add]
-- ANCHOR_END: simp

-- ANCHOR: omega
example (a b c : Nat) (h : a ≤ b) (k : b < c) : c - a + a = c := by
  omega
-- ANCHOR_END: omega

-- ANCHOR: cc
example (f : Nat → Nat → Nat) (a b c d : Nat) (p : a = b) (q : c = d) :
    f a d = f b c := by
  grind
-- ANCHOR_END: cc

-- ANCHOR: grind
example (xs ys : List Nat) (n : Nat) (h : xs.length = n) (k : ys.length < n) :
    (xs ++ ys).length < 2 * n := by
  grind
-- ANCHOR_END: grind

-- ANCHOR: search
example (P Q R : Nat → Prop) (f : ∀ n, P n → Q n) (g : ∀ n, Q n → R n) (h : P 7) :
    R 7 := by
  solve_by_elim
-- ANCHOR_END: search

-- ANCHOR: cases
def atMost (member : Bool) (price limit : Nat) : Nat :=
  if member then limit else price

example (member : Bool) (price limit : Nat) (h : limit ≤ price) :
    atMost member price limit ≤ price := by
  cases member <;> simp [atMost, h]
-- ANCHOR_END: cases

-- ANCHOR: first_of
example (a b : Nat) (h : a = b) : b ≤ a := by
  first | assumption | omega
-- ANCHOR_END: first_of

end AppD
