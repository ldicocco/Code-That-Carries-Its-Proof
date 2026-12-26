/-!
# Chapter 8 · Contracts and operators: the Lean part

A toy language whose addition can overflow, and the function that turns a program and a promise
into a statement about numbers.
-/

namespace Ch08

-- ANCHOR: language
/-- The first number that does not fit. -/
abbrev limit : Nat := 2 ^ 32

/-- The variables of a program and what they hold. -/
abbrev Store := String → Nat

inductive Expr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : Expr)
  | sub (a b : Expr)
  | div (a b : Expr)

inductive Stmt where
  | set (x : String) (e : Expr)
  | seq (first second : Stmt)
  | ite (a b : Expr) (less otherwise : Stmt)
-- ANCHOR_END: language

-- ANCHOR: run
/-- A machine that stops at an operation without a result. -/
def Expr.eval (s : Store) : Expr → Option Nat
  | lit n => some n
  | var x => some (s x)
  | add a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if m + n < limit then some (m + n) else none
  | sub a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if n ≤ m then some (m - n) else none
  | div a b => do
    let (m, n) := (← a.eval s, ← b.eval s)
    if n ≠ 0 then some (m / n) else none

def Store.put (s : Store) (x : String) (n : Nat) : Store :=
  fun y => if y = x then n else s y

def Stmt.run : Stmt → Store → Option Store
  | set x e, s => do some (s.put x (← e.eval s))
  | seq first second, s => do second.run (← first.run s)
  | ite a b less otherwise, s => do
    if (← a.eval s) < (← b.eval s) then less.run s else otherwise.run s
-- ANCHOR_END: run

-- ANCHOR: wp
/-- What has to be true for `e` to have a value for which `Q` holds. -/
def Expr.wp (s : Store) : Expr → (Nat → Prop) → Prop
  | lit n, Q => Q n
  | var x, Q => Q (s x)
  | add a b, Q => a.wp s fun m => b.wp s fun n => m + n < limit ∧ Q (m + n)
  | sub a b, Q => a.wp s fun m => b.wp s fun n => n ≤ m ∧ Q (m - n)
  | div a b, Q => a.wp s fun m => b.wp s fun n => n ≠ 0 ∧ Q (m / n)

/-- What has to be true before `c` so that it ends, and `Q` is true after it. -/
def Stmt.wp : Stmt → (Store → Prop) → Store → Prop
  | set x e, Q, s => e.wp s fun n => Q (s.put x n)
  | seq first second, Q, s => first.wp (second.wp Q) s
  | ite a b less otherwise, Q, s =>
    a.wp s fun m => b.wp s fun n =>
      (m < n → less.wp Q s) ∧ (¬ m < n → otherwise.wp Q s)
-- ANCHOR_END: wp

-- ANCHOR: sound
theorem Expr.wp_iff (s : Store) (e : Expr) (Q : Nat → Prop) :
    e.wp s Q ↔ ∃ n, e.eval s = some n ∧ Q n := by
  induction e generalizing Q with
  | lit n | var x => simp [Expr.wp, Expr.eval]
  | add a b ih₁ ih₂ | sub a b ih₁ ih₂ | div a b ih₁ ih₂ =>
    cases ha : a.eval s <;> cases hb : b.eval s <;> simp [Expr.wp, Expr.eval, *] <;> grind

theorem Stmt.wp_iff (c : Stmt) (Q : Store → Prop) (s : Store) :
    c.wp Q s ↔ ∃ t, c.run s = some t ∧ Q t := by
  induction c generalizing Q s with
  | set x e => simp [Stmt.wp, Stmt.run, Expr.wp_iff, Option.bind_eq_some_iff]; grind
  | seq first second ih₁ ih₂ =>
    simp [Stmt.wp, Stmt.run, ih₁, ih₂, Option.bind_eq_some_iff]; grind
  | ite a b less otherwise ih₁ ih₂ =>
    cases ha : a.eval s <;> cases hb : b.eval s <;> simp [Stmt.wp, Stmt.run, Expr.wp_iff, *]
    split <;> grind
-- ANCHOR_END: sound

-- ANCHOR: halves
open Expr Stmt in
def halves : Stmt :=
  seq (set "half" (div (var "a") (lit 2)))
  (seq (set "rest" (sub (var "a") (var "half")))
    (set "result" (add (var "half") (var "rest"))))

/-- What is left at the top of the program speaks of numbers only. -/
theorem halves_goal (s : Store) :
    halves.wp (fun t => t "result" = s "a") s ↔
      let a := s "a"
      2 ≠ 0 ∧ a / 2 ≤ a ∧ a / 2 + (a - a / 2) < limit ∧ a / 2 + (a - a / 2) = a := by
  simp [halves, Stmt.wp, Expr.wp, Store.put]

theorem halves_right (s : Store) (fits : s "a" < limit) :
    ∃ t, halves.run s = some t ∧ t "result" = s "a" := by
  rw [← Stmt.wp_iff, halves_goal]
  dsimp only
  omega
-- ANCHOR_END: halves

-- ANCHOR: diverge
/-- Partial correctness: if there is a result, `Q` holds of it. -/
def Partial (c : Stmt) (Q : Store → Prop) (s : Store) : Prop :=
  ∀ t, c.run s = some t → Q t

/-- A program that stops with an error keeps every promise of this kind. -/
theorem error_promises_all (c : Stmt) (s : Store) (stops : c.run s = none) :
    ∀ Q : Store → Prop, Partial c Q s := by
  simp [Partial, stops]
-- ANCHOR_END: diverge

end Ch08
