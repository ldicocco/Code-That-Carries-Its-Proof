import Std.Tactic.Do
/-! Chapter 11: loops as recursion, and as loops. -/

namespace Ch11

-- ANCHOR: coins
/-- The loop. What it changes has become its arguments. -/
def coinsFrom (coins left : Nat) : Nat × Nat :=
  if left ≥ 200 then coinsFrom (coins + 1) (left - 200) else (coins, left)
termination_by left
decreasing_by omega

def coins (cents : Nat) : Nat × Nat := coinsFrom 0 cents
-- ANCHOR_END: coins

-- ANCHOR: proof
/-- For every place at which the loop may stand, and not only for its start. -/
theorem coinsFrom_all (coins left : Nat) :
    (coinsFrom coins left).1 * 200 + (coinsFrom coins left).2 = coins * 200 + left := by
  fun_induction coinsFrom coins left <;> omega

theorem coins_all (cents : Nat) : (coins cents).1 * 200 + (coins cents).2 = cents := by
  simp [coins, coinsFrom_all]
-- ANCHOR_END: proof

-- ANCHOR: stuck
/--
error: unsolved goals
case ind.isTrue
cents : Nat
ih : ∀ (m : Nat), m < cents → (coinsFrom 0 m).fst * 200 + (coinsFrom 0 m).snd = m
h✝ : cents ≥ 200
⊢ (coinsFrom (0 + 1) (cents - 200)).fst * 200 + (coinsFrom (0 + 1) (cents - 200)).snd = cents
-/
#guard_msgs in
example (cents : Nat) : (coins cents).1 * 200 + (coins cents).2 = cents := by
  unfold coins
  induction cents using Nat.strongRecOn with
  | _ cents ih =>
    unfold coinsFrom
    split
    · skip
    · omega
-- ANCHOR_END: stuck

-- ANCHOR: gcd
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (by omega)

theorem gcd_divides (a b : Nat) : gcd a b ∣ a ∧ gcd a b ∣ b := by
  fun_induction gcd a b with
  | case1 a => simp
  | case2 a b h ih => exact ⟨(Nat.dvd_mod_iff ih.1).mp ih.2, ih.1⟩
-- ANCHOR_END: gcd

-- ANCHOR: do
def total (prices : List Nat) : Nat := Id.run do
  let mut total := 0
  for price in prices do
    total := total + price
  return total
-- ANCHOR_END: do

-- ANCHOR: mvcgen
set_option mvcgen.warning false in
open Std.Do in
theorem total_is_sum (prices : List Nat) : total prices = prices.sum := by
  generalize h : total prices = result
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 => exact ⇓⟨place, total⟩ => ⌜total + place.suffix.sum = prices.sum⌝
  all_goals simp_all <;> omega
-- ANCHOR_END: mvcgen

end Ch11
