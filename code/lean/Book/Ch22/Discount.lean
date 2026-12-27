/-!
Chapter 22: the discount of `code/verifiers/discount` as a model on natural numbers, and a
property that nobody had asked the tool about.
-/

namespace Ch22

-- ANCHOR: model
/-- What a guest pays after a discount. The discount is rounded down. -/
def afterDiscount (price percent : Nat) : Nat := price - price * percent / 100
-- ANCHOR_END: model

-- ANCHOR: monotone
/-- What costs more without the discount does not cost less with it. -/
theorem dearer_stays_dearer {cheap dear percent : Nat}
    (h : cheap ≤ dear) (p : percent ≤ 100) :
    afterDiscount cheap percent ≤ afterDiscount dear percent := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  have small : more * percent ≤ more * 100 := Nat.mul_le_mul_left more p
  have fits : cheap * percent ≤ cheap * 100 := Nat.mul_le_mul_left cheap p
  simp only [afterDiscount, Nat.add_mul]
  omega
-- ANCHOR_END: monotone

/-- Ten items one by one, or all at once: this is not the same. -/
example : 10 * afterDiscount 5 10 = 50 ∧ afterDiscount 50 10 = 45 := by decide

end Ch22
