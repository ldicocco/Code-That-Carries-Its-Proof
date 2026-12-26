import Book.Ch18.Compiler
/-!
# Chapter 18 · A promise that arrives at the machine

What is proved of the source holds of the compiled code, without another look at either.
-/

namespace Ch18

-- ANCHOR: till
/-- Chapter 1's numbers: an equal share, and the cents that are left over. -/
def till (total guests : Nat) : Env
  | "guests" => guests
  | "share" => (total / guests : Nat)
  | "extra" => (total % guests : Nat)
  | _ => 0
-- ANCHOR_END: till

-- ANCHOR: source
theorem source_keeps_all (total guests : Nat) :
    bill.eval (till total guests) = total := by
  have whole := Nat.div_add_mod total guests
  simp only [bill, Expr.eval, till]
  exact_mod_cast whole
-- ANCHOR_END: source

-- ANCHOR: machine
theorem machine_keeps_all (total guests : Nat) :
    run (till total guests) (compile bill) [] = some [(total : Int)] := by
  rw [prints_the_value, source_keeps_all]
-- ANCHOR_END: machine

end Ch18
