/-!
# Chapter 3 · Propositions as types, again

The connectives in Lean, next to the AnTT versions of `code/antt/src/Ch03.antt`.
-/

namespace Ch03

-- ANCHOR: implication
theorem modus {A B : Prop} : (A → B) → A → B :=
  fun f a => f a

theorem chain {A B C : Prop} : (A → B) → (B → C) → A → C :=
  fun f g a => g (f a)
-- ANCHOR_END: implication

-- ANCHOR: and
theorem and_swap {A B : Prop} : A ∧ B → B ∧ A :=
  fun p => ⟨p.2, p.1⟩
-- ANCHOR_END: and

-- ANCHOR: or
theorem or_swap {A B : Prop} : A ∨ B → B ∨ A
  | .inl a => .inr a
  | .inr b => .inl b
-- ANCHOR_END: or

-- ANCHOR: which
def which {A B : Type} : A ⊕ B → Nat
  | .inl _ => 0
  | .inr _ => 1
-- ANCHOR_END: which

-- ANCHOR: not
theorem contrapositive {A B : Prop} : (A → B) → ¬B → ¬A :=
  fun f notB a => notB (f a)

theorem anything {A : Prop} : False → A :=
  fun impossible => nomatch impossible
-- ANCHOR_END: not

-- ANCHOR: double
theorem double (n : Nat) : ∃ m, m = n + n :=
  ⟨n + n, rfl⟩
-- ANCHOR_END: double

-- ANCHOR: choose
def chooseData {A B : Type} {R : A → B → Prop}
    (h : (a : A) → { b : B // R a b }) : { f : A → B // ∀ a, R a (f a) } :=
  ⟨fun a => (h a).val, fun a => (h a).property⟩

theorem choose {A B : Type} {R : A → B → Prop}
    (h : ∀ a, ∃ b, R a b) : ∃ f : A → B, ∀ a, R a (f a) :=
  ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

/-- info: 'Ch03.chooseData' does not depend on any axioms -/
#guard_msgs in
#print axioms chooseData

/-- info: 'Ch03.choose' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms choose
-- ANCHOR_END: choose

-- ANCHOR: induction
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem gauss : ∀ n, sumTo n + sumTo n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      have ih := gauss n
      simp only [sumTo, Nat.add_mul, Nat.mul_add] at *
      omega
-- ANCHOR_END: induction

-- ANCHOR: pay
/-- The change, with evidence that it is right, or evidence that the cash is short. -/
def pay : (due cash : Nat) → { change : Nat // due + change = cash } ⊕' (cash < due)
  | 0, cash => .inl ⟨cash, by omega⟩
  | due + 1, 0 => .inr (by omega)
  | due + 1, cash + 1 =>
    match pay due cash with
    | .inl ⟨change, h⟩ => .inl ⟨change, by omega⟩
    | .inr short => .inr (by omega)
-- ANCHOR_END: pay

end Ch03
