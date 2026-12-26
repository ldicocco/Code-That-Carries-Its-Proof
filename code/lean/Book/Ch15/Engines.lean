import Std.Tactic.BVDecide

/-!
# Chapter 15 · Engines

What the tactics write, what they are made for, and how they say no.
-/

namespace Ch15

-- ANCHOR: coffee
theorem coffee (x y : Nat) (budget : 2 * x + 3 * y ≤ 12) (hx : 3 ≤ x) (hy : 3 ≤ y) : False := by
  omega
-- ANCHOR_END: coffee

-- ANCHOR: parity
theorem parity (x y : Nat) (h : 2 * x = 2 * y + 1) : False := by omega
-- ANCHOR_END: parity

-- ANCHOR: simp
theorem tidy (f : Nat → Nat) (n : Nat) : f (0 + (0 + n)) = f n := by
  simp only [Nat.zero_add]
-- ANCHOR_END: simp

-- ANCHOR: products
theorem rounded_down (total guests : Nat) : guests * (total / guests) ≤ total := by
  have := Nat.div_add_mod total guests
  omega

theorem more_costs_more (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

theorem joined (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  grind
-- ANCHOR_END: products

-- ANCHOR: chain
theorem chain (P : Nat → Prop) (h : ∀ n, P (n + 1) → P n) (p : P 40) : P 0 := by
  solve_by_elim (maxDepth := 50)
-- ANCHOR_END: chain

-- ANCHOR: refuted
/--
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
where
 c := ↑a
-/
#guard_msgs in
example (a b : Nat) (h : a ≤ b) : a < b := by omega
-- ANCHOR_END: refuted

-- ANCHOR: bits
theorem no_carry (x y : BitVec 32) (h : x &&& y = 0) : x + y = x ||| y := by
  bv_decide

/-- info: 'Ch15.no_carry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 no_carry._native.bv_decide.ax_1_5] -/
#guard_msgs (whitespace := lax) in #print axioms no_carry
-- ANCHOR_END: bits

end Ch15
