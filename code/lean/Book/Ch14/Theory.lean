/-!
# Chapter 14 · Two kernels, two theories

Proof irrelevance, quotients and axioms, on Lean's side.
-/

namespace Ch14

-- ANCHOR: irrelevant
example (P : Prop) (h k : P) : h = k := rfl
-- ANCHOR_END: irrelevant

-- ANCHOR: subset
def Priced := { cents : Nat // 0 < cents }

theorem same_price (a b : Priced) (same : a.val = b.val) : a = b := Subtype.ext same
-- ANCHOR_END: subset

-- ANCHOR: either
def Either (A B : Prop) : Prop :=
  ∀ C : Prop, (A → C) → (B → C) → C
-- ANCHOR_END: either

-- ANCHOR: pick
/--
error: Tactic `cases` failed with a nested error:
Tactic `induction` failed: recursor `Or.casesOn` can only eliminate into `Prop`
-/
#guard_msgs (substring := true) in
def which (A B : Prop) (h : A ∨ B) : Nat :=
  match h with
  | .inl _ => 0
  | .inr _ => 1
-- ANCHOR_END: pick

-- ANCHOR: split
def Swapped (p q : Nat × Nat) : Prop := q = (p.2, p.1)

def Split : Type := Quot Swapped

def shares (a b : Nat) : Split := Quot.mk _ (a, b)

theorem swap (a b : Nat) : shares a b = shares b a := Quot.sound rfl

theorem same_sum (p q : Nat × Nat) (h : Swapped p q) : p.1 + p.2 = q.1 + q.2 := by
  subst h; exact Nat.add_comm ..

def total : Split → Nat := Quot.lift (fun p => p.1 + p.2) same_sum

example (a b : Nat) : total (shares a b) = a + b := rfl
-- ANCHOR_END: split

-- ANCHOR: unmoved
theorem unmoved (e : Bool = Bool) (b : Bool) : cast e b = b := rfl

theorem no_flip (e : Bool = Bool) (moved : cast e true = false) : False := by
  cases moved
-- ANCHOR_END: unmoved

-- ANCHOR: kept
theorem value_kept : (⟨Bool, true⟩ : (A : Type) × A) ≠ ⟨Bool, false⟩ := by
  intro h; cases h
-- ANCHOR_END: kept

-- ANCHOR: axioms
theorem by_computing : 2 ^ 10 = 1024 := rfl
theorem by_omega (a b : Nat) (h : a < b) : ¬ b ≤ a := by omega
theorem by_grind (a b : Nat) (h : a < b) : ¬ b ≤ a := by grind
theorem by_running : (List.range 2000).length = 2000 := by native_decide

/-- info: 'Ch14.by_computing' does not depend on any axioms -/
#guard_msgs in #print axioms by_computing

/-- info: 'Ch14.by_omega' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms by_omega

/-- info: 'Ch14.by_grind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms by_grind

/-- info: 'Ch14.by_running' depends on axioms: [by_running._native.native_decide.ax_1_1] -/
#guard_msgs in #print axioms by_running
-- ANCHOR_END: axioms

-- ANCHOR: false
axiom free_lunch (price : Nat) : price = 0

theorem all_the_same (a b : Nat) : a = b := (free_lunch a).trans (free_lunch b).symm

/-- info: 'Ch14.all_the_same' depends on axioms: [free_lunch] -/
#guard_msgs in #print axioms all_the_same
-- ANCHOR_END: false

end Ch14
