/-! Chapter 10: what "at most once" and "exactly once" are worth, in a model. -/

namespace Ch10

-- ANCHOR: rules
/-- Contraction: a value is used twice. -/
def twice (x : α) : α × α := (x, x)

/-- Weakening: a value is not used at all. -/
def never (_ : α) : Unit := ()
-- ANCHOR_END: rules

-- ANCHOR: steps
/-- What a program can do with vouchers, which it calls by names. -/
inductive Step where
  | sell (name : String) (cents : Nat)
  | redeem (name : String)

structure State where
  held : List (String × Nat) := []
  till : Nat := 0
  sold : Nat := 0

/-- One step. A name that is not there, or not there any more, stops the program. -/
def Step.run (s : State) : Step → Option State
  | sell name cents =>
    some { s with held := (name, cents) :: s.held, sold := s.sold + cents }
  | redeem name => do
    let cents ← s.held.lookup name
    some { s with held := s.held.eraseP (name == ·.1), till := s.till + cents }

def run (s : State) : List Step → Option State
  | [] => some s
  | step :: rest => do run (← step.run s) rest
-- ANCHOR_END: steps

-- ANCHOR: disciplines
/-- No voucher is used twice. -/
def Affine (program : List Step) (last : State) : Prop := run {} program = some last

/-- No voucher is used twice, and none is left. -/
def Linear (program : List Step) (last : State) : Prop :=
  run {} program = some last ∧ last.held = []
-- ANCHOR_END: disciplines

-- ANCHOR: proof
def worth (held : List (String × Nat)) : Nat := (held.map (·.2)).sum

theorem worth_erase {held : List (String × Nat)} (found : held.lookup name = some cents) :
    worth (held.eraseP (name == ·.1)) + cents = worth held := by
  induction held with
  | nil => simp at found
  | cons first rest ih =>
    cases same : name == first.1 <;> simp [List.lookup, List.eraseP, same] at found ⊢
    · have := ih found
      simp only [worth, List.map_cons, List.sum_cons] at *
      omega
    · simp [worth, found, Nat.add_comm]

/-- What is held and what is in the till is what was sold. -/
theorem conserved {program : List Step} {s t : State} (ran : run s program = some t)
    (before : worth s.held + s.till = s.sold) : worth t.held + t.till = t.sold := by
  induction program generalizing s with
  | nil => simp_all [run]
  | cons step rest ih =>
    cases step with
    | sell name cents =>
      refine ih (s := _) ran ?_
      simp only [worth, List.map_cons, List.sum_cons] at *
      omega
    | redeem name =>
      cases found : s.held.lookup name with
      | none => simp [run, Step.run, found] at ran
      | some cents =>
        simp only [run, Step.run, found, Option.bind_eq_bind, Option.bind_some] at ran
        refine ih ran ?_
        have := worth_erase found
        simp only
        omega
-- ANCHOR_END: proof

-- ANCHOR: corollaries
theorem affine_loses {program : List Step} (h : Affine program last) :
    last.till ≤ last.sold := by
  have := conserved h rfl
  omega

theorem linear_keeps {program : List Step} (h : Linear program last) :
    last.till = last.sold := by
  have := conserved h.1 rfl
  simpa [h.2, worth] using this
-- ANCHOR_END: corollaries

end Ch10
