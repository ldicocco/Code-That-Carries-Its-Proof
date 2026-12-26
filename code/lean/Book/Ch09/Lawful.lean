/-! Chapter 9: proofs as fields, of a value and of a class. -/

namespace Ch09

-- ANCHOR: receipt
/-- A receipt, with the proof that its total is right. -/
structure Receipt where
  lines : List Nat
  total : Nat
  adds_up : total = lines.sum

def Receipt.add (receipt : Receipt) (price : Nat) : Receipt where
  lines := receipt.lines ++ [price]
  total := receipt.total + price
  adds_up := by simp [receipt.adds_up]
-- ANCHOR_END: receipt

-- ANCHOR: sort
/-- Puts `x` before the first item that it may stand before. -/
def insert (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if before x y then x :: y :: rest else y :: insert before x rest

def sort (before : α → α → Bool) : List α → List α
  | [] => []
  | x :: rest => insert before x (sort before rest)
-- ANCHOR_END: sort

-- ANCHOR: wines
/-- Whether a wine may stand before another. Without two prices there is nothing to compare. -/
def cheaper : Option Nat → Option Nat → Bool
  | some a, some b => a ≤ b
  | _, _ => true

#guard sort cheaper [some 30, some 20, some 10] = [some 10, some 20, some 30]
#guard sort cheaper [some 30, none, some 20, some 10] = [some 30, none, some 10, some 20]
-- ANCHOR_END: wines

-- ANCHOR: lawful
/-- What a test has to satisfy for a sort to mean something. -/
structure Lawful (before : α → α → Bool) : Prop where
  total : ∀ a b, before a b ∨ before b a
  trans : ∀ a b c, before a b → before b c → before a c

theorem cheaper_is_lawless : ¬ Lawful cheaper := fun laws =>
  absurd (laws.trans (some 30) none (some 10) rfl rfl) (by decide)
-- ANCHOR_END: lawful

-- ANCHOR: sorted
/-- Every item may stand before every later one. -/
abbrev Sorted (before : α → α → Bool) (list : List α) : Prop :=
  list.Pairwise (before · ·)

theorem mem_insert (before : α → α → Bool) (x y : α) (list : List α) :
    y ∈ insert before x list ↔ y = x ∨ y ∈ list := by
  induction list with
  | nil => simp [insert]
  | cons z rest ih => grind [insert]

theorem insert_sorted {before : α → α → Bool} (laws : Lawful before) (x : α)
    {list : List α} (sorted : Sorted before list) :
    Sorted before (insert before x list) := by
  induction list with
  | nil => simp [insert, Sorted]
  | cons y rest ih =>
    grind [insert, mem_insert, List.pairwise_cons, laws.total x y, laws.trans x y]

theorem sort_sorted {before : α → α → Bool} (laws : Lawful before) (list : List α) :
    Sorted before (sort before list) := by
  induction list with
  | nil => simp [sort, Sorted]
  | cons x rest ih => exact insert_sorted laws x ih
-- ANCHOR_END: sorted

-- ANCHOR: priced
/-- Things with a price. -/
class Priced (α : Type) where
  cents : α → Nat
  modest : ∀ x, cents x ≤ 100000
  price : α → UInt32
  price_is : ∀ x, (price x).toNat = cents x

open Priced in
theorem price_of_two [Priced α] [Priced β] (a : α) (b : β) :
    (price a + price b).toNat = cents a + cents b := by
  have := modest a
  have := modest b
  simp [UInt32.toNat_add, price_is]
  omega
-- ANCHOR_END: priced

end Ch09
