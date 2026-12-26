import Book.Ch01.Split

/-!
# Chapter 5 · Types that mention values

Vectors that know their length, results that carry their evidence, and a bill with a line
for each guest.
-/

namespace Ch05

open Ch01 (split Fair split_fair)

-- ANCHOR: vect
inductive Vect (α : Type) : Nat → Type where
  | nil : Vect α 0
  | cons {n : Nat} (head : α) (tail : Vect α n) : Vect α (n + 1)
-- ANCHOR_END: vect

namespace Vect

-- ANCHOR: head
def head {α : Type} {n : Nat} : Vect α (n + 1) → α
  | cons first _ => first
-- ANCHOR_END: head

-- ANCHOR: append
def append {α : Type} {m n : Nat} : Vect α n → Vect α m → Vect α (m + n)
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)
-- ANCHOR_END: append

-- ANCHOR: stored
/-- Reads the length off the first element, without a walk to the end. -/
def size {α : Type} {n : Nat} : Vect α n → Nat
  | nil => 0
  | cons (n := rest) _ _ => rest + 1

/-- info: 3 -/
#guard_msgs in
#eval (cons 'a' (cons 'b' (cons 'c' nil))).size
-- ANCHOR_END: stored

def toList {α : Type} {n : Nat} : Vect α n → List α
  | nil => []
  | cons x xs => x :: xs.toList

-- ANCHOR: swap
/-- The first `n` guests go to the end of the table. -/
def swap {α : Type} {m n : Nat} (front : Vect α n) (back : Vect α m) : Vect α (m + n) :=
  Nat.add_comm n m ▸ append back front
-- ANCHOR_END: swap

-- ANCHOR: swap_right
theorem toList_append {α : Type} {m n : Nat} (xs : Vect α n) (ys : Vect α m) :
    (append xs ys).toList = xs.toList ++ ys.toList := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, toList, ih]

theorem toList_cast {α : Type} {m n : Nat} (same : m = n) (v : Vect α m) :
    (same ▸ v : Vect α n).toList = v.toList := by
  subst same; rfl

theorem swap_right {α : Type} {m n : Nat} (front : Vect α n) (back : Vect α m) :
    (swap front back).toList = back.toList ++ front.toList := by
  rw [swap, toList_cast, toList_append]
-- ANCHOR_END: swap_right

end Vect

-- ANCHOR: beside
theorem swap_length {α : Type} (front back : List α) :
    (back ++ front).length = (front ++ back).length := by
  simp only [List.length_append]; omega
-- ANCHOR_END: beside

-- ANCHOR: certified
def fair_split (total guests : Nat) (some_guest : 0 < guests) :
    { shares : List Nat // Fair total guests shares } :=
  ⟨split total guests, split_fair total guests some_guest⟩
-- ANCHOR_END: certified

-- ANCHOR: use
/-- info: [334, 333, 333] -/
#guard_msgs in
#eval (fair_split 1000 3 (by decide)).val
-- ANCHOR_END: use

-- ANCHOR: meets
/-- The programs that take an `x` with `Pre x` to a `y` with `Post x y`. -/
def Meets {α β : Type} (Pre : α → Prop) (Post : α → β → Prop) : Type :=
  (x : α) → Pre x → { y : β // Post x y }
-- ANCHOR_END: meets

-- ANCHOR: bill
theorem sum_zip (names : List String) (shares : List Nat)
    (same : shares.length = names.length) :
    ((names.zip shares).map Prod.snd).sum = shares.sum := by
  rw [List.map_snd_zip (by omega)]

/-- One line for each guest, and evidence that the lines add up to the total. -/
def bill (total : Nat) (names : List String) (some_guest : 0 < names.length) :
    { lines : List (String × Nat) // (lines.map Prod.snd).sum = total } :=
  let ⟨shares, fair⟩ := fair_split total names.length some_guest
  ⟨names.zip shares, by rw [sum_zip names shares fair.count, fair.exact]⟩

/-- info: [("Ada", 334), ("Kurt", 333), ("Per", 333)] -/
#guard_msgs in
#eval (bill 1000 ["Ada", "Kurt", "Per"] (by decide)).val
-- ANCHOR_END: bill

end Ch05
